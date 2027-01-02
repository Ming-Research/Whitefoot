module

public import Whitefoot.FormedRows.Begin
public import Whitefoot.FormedRows.Discard
public import Whitefoot.FormedRows.Branches

/-! # From the statement at a position to all its rows

The source's position supplies the fuel and the following edge. Saving
operands changes the statement and the scope, but preserves both facts.
-/

@[expose] public section


namespace Kernel.FormedRows

open DescribeProof.Formed (prodAt)
open DescribeProof.RootTypes (node_of)

variable {prm : RowParams} {src : Source} {f : SourceFn} {pos : SPos} {ph : Nat}
  {pi : PosInfo} {tail : Prop} {act : ActId}

structure Prepared (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos)
    (pi : PosInfo) (tail : Prop) : Prop where
  original : ∀ e ∈ rowExprs pi.stmt, Original pi.fuel e
  run : ∀ (scope : List (String × String)) (ph : Nat), Phase prm src f pos ph → ∀ act,
    StatementFlows prm src f tail posInfo pos ph act {pi with stmt := effective pi, scope}

private theorem unchanged (empty : rowExprs pi.stmt = []) : effective pi = pi.stmt := by
  simp [effective, partMove?, endedOwners, empty]

private theorem not_return (info : posInfo f pos = some pi) (other : pi.stmt.prod ≠ "return_stmt") :
    prodAt f.body pos ≠ some "return_stmt" := by
  rw [prod_info info]
  exact fun eq => other (Option.some.inj eq)

set_option maxHeartbeats 1000000 in
private theorem prepare (formed : SourceFormed prm src) (fn : src.fn? f.name = some f)
    (info : posInfo f pos = some pi) (allowed : pi.stmt.prod = "return_stmt" → tail) :
    Prepared prm src f pos pi tail := by
  have mem : f ∈ src.fns := List.mem_of_find?_eq_some fn
  obtain ⟨s, atPos, eq⟩ := Option.map_eq_some_iff.mp info
  have stmt : s.stmt = pi.stmt := congrArg PosInfo.stmt eq
  have arr : Arrivals prm src f pi.next := by rw [← eq]; exact following_ok
  obtain ⟨syntaxOk, placed⟩ := syntax_at formed mem atPos
  rw [stmt] at syntaxOk placed
  have h := within_info info (syntaxOk.checked placed)
  have kinds : pi.stmt.prod ∈ ["loop_stmt", "invariant_stmt", "break_stmt", "continue_stmt"] ∨
      pi.stmt.prod ∈ ["if_stmt", "value_if", "match_stmt"] ∨ pi.stmt.prod = "for_stmt" ∨
      pi.stmt.prod = "atomic_stmt" ∨ pi.stmt.prod = "give_stmt" ∨ pi.stmt.prod = "set_stmt" ∨
      pi.stmt.prod = "let_stmt" ∨ pi.stmt.prod = "expr_stmt" ∨ pi.stmt.prod = "return_stmt" := by
    have names := syntaxOk.name
    simp only [DeliveryProof.stmtNames, List.mem_cons, List.not_mem_nil, or_false] at names ⊢
    grind
  rcases kinds with simple | branch | counted | atomic | give | store | bind | call | ret
  · have empty : rowExprs pi.stmt = [] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at simple
      rcases simple with h | h | h | h <;> simp [rowExprs, h]
    refine ⟨by simp [empty], ?_⟩
    intro scope phase _ a
    rw [unchanged empty]
    exact simple_ends simple placed arr
  · obtain ⟨ks, shape⟩ := node_of (x := pi.stmt) (q := pi.stmt.prod) rfl (by
      intro eq; rw [eq] at branch; simp at branch)
    have which : pi.stmt.prod ∈ ["if_stmt", "match_stmt", "value_if", "give_stmt", "set_stmt"] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at branch ⊢
      grind
    obtain ⟨all, selected⟩ := selected_after shape h which
    have other := not_return info (by intro eq; rw [eq] at branch; simp at branch)
    refine ⟨all, fun scope phase _ a => branch_ends formed ?_ selected arr other⟩
    change (effective pi).prod ∈ _
    rw [effective_prod]
    exact branch
  · have empty : rowExprs pi.stmt = [] := by simp [rowExprs, counted]
    refine ⟨by simp [empty], ?_⟩
    intro scope phase _ a
    rw [unchanged empty]
    exact counted_ends counted h.full arr (not_return info (by rw [counted]; decide))
  · have empty : rowExprs pi.stmt = [] := by simp [rowExprs, atomic]
    refine ⟨by simp [empty], ?_⟩
    intro scope phase _ a
    rw [unchanged empty]
    exact begin_ends formed atomic h.full arr placed (enters_atomic atPos ((congrArg Tree.prod stmt).trans atomic))
  · obtain ⟨ks, shape⟩ := node_of give (by decide)
    obtain ⟨all, selected⟩ := selected_after shape h (by decide)
    have site : (enclosingInit f.body pos).isSome = true := by
      simp [statementPlaced, give] at placed
      exact placed.1
    exact ⟨all, fun _ _ _ _ => give_ends formed (effective_prod.trans give) selected arr site⟩
  · obtain ⟨all, assign⟩ := assignment_after h store
    exact ⟨all, fun _ _ _ _ => store_ends formed (effective_prod.trans store) assign arr⟩
  · obtain ⟨ks, shape⟩ := node_of bind (by decide)
    have b : Binding pi.stmt := by rw [shape]; exact binding (shape ▸ h.good)
    obtain ⟨all, ready⟩ := binding_after h b
    exact ⟨all, fun _ _ _ _ => let_ends formed (effective_prod.trans bind) ready arr
      (not_return info (by rw [bind]; decide))⟩
  · obtain ⟨ks, shape⟩ := node_of call (by decide)
    obtain ⟨all, ck, rest, kids, args⟩ := expression_after shape h
    exact ⟨all, fun _ _ phase _ => discard_ends formed (effective_prod.trans call) kids args arr info rfl phase⟩
  · obtain ⟨ks, shape⟩ := node_of ret (by decide)
    obtain ⟨all, exprs⟩ := return_after shape h
    exact ⟨all, fun _ _ _ _ => return_ends formed (effective_prod.trans ret) fn (allowed ret) exprs arr⟩

theorem source_ends (formed : SourceFormed prm src) (fn : src.fn? f.name = some f)
    (phase : Phase prm src f pos ph) (allowed : prodAt f.body pos = some "return_stmt" → tail) :
    Flows src tail (Next prm src f)
      (sourceRowOf prm src posInfo {fn := f.name, pos, phase := ph} act) := by
  simp only [sourceRowOf, sourceRowWith, fn]
  cases info : posInfo f pos with
  | none => exact .outside _ (by decide +kernel)
  | some pi =>
    have ready := prepare formed fn info (fun ret => allowed ((prod_info info).trans (congrArg some ret)))
    dsimp only
    cases stage : listStage? prm src f.name pi.stmt ph with
    | some data =>
      obtain ⟨es, i, second⟩ := data
      obtain ⟨ret, same, lt, after, held⟩ := list_stage (phase.bound _ info) stage
      have orig := ready.original
      simp only [rowExprs, ret] at orig
      rw [← same] at orig
      refine list_ends (next := Next prm src f) (pt := {fn := f.name, pos, phase := ph})
        (pi := pi) (second := second) formed orig lt ⟨rfl, rfl, Phase.listed (ph := afterListed es.length i) ?_ info after⟩
        ⟨rfl, rfl, Phase.listed (ph := 20 + 2 * i + 1) (by omega) info held⟩
      unfold afterListed
      split <;> omega
    | none =>
      dsimp only
      by_cases staged : (stagedList? prm src f.name pi.stmt).isSome = true
      · rw [statementMove?, ite_eq_left staged]
        have ret : pi.stmt.prod = "return_stmt" := by
          unfold stagedList? at staged
          split at staged
          · exact eq_of_beq (by assumption)
          · cases staged
        have orig := ready.original
        simp only [rowExprs, ret] at orig
        have arr : Arrivals prm src f pi.next := by
          obtain ⟨s, _, eq⟩ := Option.map_eq_some_iff.mp info
          rw [← eq]
          exact following_ok
        exact return_ends (pi := pi) formed ret fn (allowed ((prod_info info).trans (congrArg some ret)))
          (fun e he => (orig e he).1) arr
      rw [statementMove?, ite_eq_right staged]
      cases move : partMove? pi.scope pi.stmt with
      | none =>
        have run := ready.run pi.scope ph phase act
        simp only [effective, move, Option.map_none, Option.getD_none] at run
        exact run
      | some m =>
        dsimp only
        by_cases zero : ph = 0
        · subst ph
          exact hold_ends (next := Next prm src f) (pt := {fn := f.name, pos, phase := 0})
            (pi := pi) (phase := afterPartMove) (part_move ready.original move).1
            ⟨rfl, rfl, Phase.low⟩
        · have next : Phase prm src f pos (if ph = afterPartMove then 0 else ph) := by
            split
            · exact Phase.low
            · exact phase
          have run := ready.run (m.names pos ++ pi.scope) _ next act
          simp only [effective, move, Option.map_some, Option.getD_some] at run
          simpa only [zero, ↓reduceIte] using run

end Kernel.FormedRows
