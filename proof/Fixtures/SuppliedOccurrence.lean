import Whitefoot.CallProof.Incoming
import Whitefoot.DescribeProof.Returns.Statements

/-! # A supplied return uses the binding at its own call

Use the two occurrences of join from BoundAppend (#2261). The offset is
forced even though SuppliedAt existentially quantifies the callee path.
-/

namespace Kernel.DescribeProof.SuppliedOccurrence

open EntryCalls Returns

private def invocation (offset : Nat) : Tree :=
  .node "call" [.node "callee" [.leaf { shape := .lower, text := "join", start := offset, stop := offset + 4 }]]

private def callerFn : SourceFn :=
  { name := "joined", params := [], results := [],
    body := [.node "expr_stmt" [invocation 10], .node "expr_stmt" [invocation 40]] }

private def source : Source := { aliases := [], fns := [callerFn] }
private def point (i : Nat) : SourcePt := { fn := "joined", pos := [i] }

theorem occurrences (prm : RowParams) :
    AtToken prm source (point 0) 10 ["join"] ∧ AtToken prm source (point 1) 40 ["join"] := by
  constructor
  · exact ⟨callerFn, .node "expr_stmt" [invocation 10], .node "expr" [invocation 10],
      (invocation 10).kids, (invocation 10).kids.head!, Tok.mk .lower "join" 10 14, rfl, rfl,
      .inl ⟨.node "expr_stmt" [invocation 10], .inl ⟨rfl, rfl, rfl⟩, .alone rfl rfl⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨callerFn, .node "expr_stmt" [invocation 40], .node "expr" [invocation 40],
      (invocation 40).kids, (invocation 40).kids.head!, Tok.mk .lower "join" 40 44, rfl, rfl,
      .inl ⟨.node "expr_stmt" [invocation 40], .inl ⟨rfl, rfl, rfl⟩, .alone rfl rfl⟩,
      rfl, rfl, rfl, rfl, rfl⟩

theorem first_offset (prm : RowParams) (k : Nat) {path : List String} : AtToken prm source (point 0) k path → k = 10 := by
  rintro ⟨f, s, e, ck, c, tok, hf, hs, placed, kids, found, head, start, _⟩
  have hf : some callerFn = some f := hf
  cases hf
  have hs : some (Tree.node "expr_stmt" [invocation 10]) = some s := hs
  cases hs
  rcases placed with ⟨s, rowed, callAt⟩ | ⟨_, _, _, stage, _⟩
  · rcases rowed with ⟨_, _, rfl⟩ | ⟨phase, _⟩
    · have eq : e = .node "expr" [invocation 10] := by
        exact rowCall_same (s := .node "expr_stmt" [invocation 10])
          (fun h => absurd (show "expr_stmt" = "let_stmt" from h) (by decide))
          callAt (.alone rfl rfl)
      subst e
      have ident : [invocation 10] = [Tree.node "call" ck] := kids
      unfold invocation at ident
      cases ident
      have idC : some (Tree.node "callee" [.leaf (Tok.mk .lower "join" 10 14)]) = some c := found
      cases idC
      have same : tok.start = 10 := by
        have idT : some (Tok.mk .lower "join" 10 14) = some tok := head
        cases idT
        rfl
      exact start.symm.trans same
    · cases phase
  · cases stage

theorem other_binding (R : Reader) (src : SourceProgram) (layout : R.source src = source)
    (a b : CallTarget) (entry : SourcePt) (passed : List (String × Held))
    (first : (R.params src).target "joined" 10 = some a)
    (second : (R.params src).target "joined" 40 = some b)
    (selected : b.kind = .supplied entry) (different : a.kind ≠ b.kind) :
    (∃ k, AtToken (R.params src) (R.source src) (point 1) k ["join"] ∧
      (R.params src).target (point 1).fn k = some b) ∧
    ¬ SuppliedAt R src (point 0) entry passed := by
  refine ⟨⟨40, layout.symm ▸ (occurrences (R.params src)).2, second⟩, ?_⟩
  rintro ⟨k, t, _, _, _, _, found, kind, _, _, _, _, _, _, _, path, token⟩
  rw [layout] at token
  rw [first_offset _ k token] at found
  obtain rfl := Option.some.inj (first.symm.trans found)
  exact different (kind.trans selected.symm)

/-- Even hiding the path and the selected target cannot make the second
entry an entry of the first occurrence. -/
theorem other_entry (prm : RowParams) (a b : CallTarget) (entry : SourcePt)
    (first : prm.target "joined" 10 = some a) (second : prm.target "joined" 40 = some b)
    (chosen : b.kind = .supplied entry) (different : a.kind ≠ b.kind) :
    CallProof.Incoming.Selected prm source (point 1) entry b ∧
    ¬ ∃ t, CallProof.Incoming.Selected prm source (point 0) entry t := by
  refine ⟨⟨40, ["join"], (occurrences prm).2, second, chosen⟩, ?_⟩
  rintro ⟨t, k, _, token, found, kind⟩
  rw [first_offset prm k token] at found
  obtain rfl := Option.some.inj (first.symm.trans found)
  exact different (kind.trans chosen.symm)

end Kernel.DescribeProof.SuppliedOccurrence
