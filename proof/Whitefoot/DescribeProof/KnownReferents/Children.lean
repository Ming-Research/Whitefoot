module

public import Whitefoot.DescribeProof.KnownReferents.Initializers

/-!
# Expressions immediately inside a statement (part L8, #2193)

The row can wrap a call in an expression, or take a condition from the
value form of a binding. In each case trace the operands to the children
of the source statement, restoring moves of held values.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (Back Own exprNames matched node_of root_of stmt_derived written_prod found_prod)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove}
  {s s0 c e : Tree} {rest : List Tree}

def directKinds : List String :=
  ["give_stmt", "set_stmt", "return_stmt", "if_stmt", "value_if", "expr_stmt", "let_stmt"]

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns) (hs : stmtAt f.body q = some s0)
  (b : Back s0 m s)
include reads hf hs b

theorem child_seen (is : s.prod ∈ directKinds) (mem : c ∈ s.kids) (kind : c.prod ∈ exprNames) :
    Seen f q (m.written c) := by
  have all : ∀ n ∈ directKinds, n ∉ RootTypes.guardNames ∧ n ≠ "" ∧ Listed.erased true n = false := by decide
  rw [b.prod] at is
  obtain ⟨other, node, live⟩ := all _ is
  refine stmt_seen reads hf hs other node ((Own.self live).kid (root_of (stmt_derived reads hf hs)) ?_ ?_)
  · rw [b.kids]
    exact List.mem_map_of_mem mem
  · rw [written_prod b.atoms]
    exact kind

theorem child_args (is : s.prod ∈ directKinds) (mem : e ∈ s.kids) (expr : e.prod = "expr") :
    Args (Operand f q m) e :=
  seen_args b.atoms (child_seen reads hf hs b is mem (by rw [expr]; decide)) expr

theorem wrapped_args (is : s.prod ∈ directKinds) (mem : c ∈ s.kids) (call : c.prod = "call") :
    Args (Operand f q m) (.node "expr" [c]) := by
  obtain ⟨ks, rfl⟩ := node_of call (by decide)
  exact call_operands b.atoms (ck := ks) rfl (child_seen reads hf hs b is mem (show "call" ∈ exprNames by decide))

theorem standalone_args (is : s.prod = "expr_stmt") (kids : s.kids = c :: rest) :
    Args (Operand f q m) (.node "expr" [c]) := by
  refine wrapped_args reads hf hs b (by rw [is]; decide) (by rw [kids]; exact List.mem_cons_self) ?_
  have d := (stmt_derived reads hf hs).self
  obtain ⟨ks, shape⟩ := node_of (b.prod.symm.trans is) (by decide)
  have same := b.kids
  rw [shape, kids, List.map_cons] at same
  have same : ks = m.written c :: rest.map m.written := same
  rw [shape, same] at d
  exact (written_prod b.atoms c).symm.trans (RootTypes.stmt_call d)

theorem condition_args (kind : (testKind? s).getD s.prod = "if_stmt")
    (expr : (matched s).kids.find? (·.prod == "expr") = some e) : Args (Operand f q m) e := by
  unfold matched at expr
  cases form : valueForm? s with
  | none =>
    rw [form, Option.getD_none] at expr
    have is : s.prod = "if_stmt" ∨ s.prod = "value_if" := by
      unfold testKind? at kind
      rw [form, Option.getD_none] at kind
      split at kind
      · next h => exact .inl h
      · next h => exact .inr h
      · exact absurd (show "match_stmt" = "if_stmt" from kind) (by decide)
      · exact absurd (show "match_stmt" = "if_stmt" from kind) (by decide)
      · exact .inl kind
    exact child_args reads hf hs b (by rcases is with h | h <;> rw [h] <;> decide)
      (List.mem_of_find?_eq_some expr) (found_prod expr)
  | some v =>
    rw [form, Option.getD_some] at expr
    have is := (RootTypes.value_right form).1
    have form0 := RootTypes.value_back b is
    rw [form, Option.map_some] at form0
    obtain ⟨is0, mem, right⟩ := RootTypes.value_right form0
    have right' := (RootTypes.value_right form).2.2
    have apart : ∀ n ∈ letRights, n ≠ "atom" ∧ n ≠ "callee" := by decide
    have expr0 := b.inner (apart _ right').1 (apart _ right').2 expr
    have R := root_of (stmt_derived reads hf hs)
    have own := (RootTypes.right_own R is0 mem right).kid R (List.mem_of_find?_eq_some expr0)
      (by rw [found_prod expr0]; decide)
    exact seen_args b.atoms (stmt_seen reads hf hs (by rw [is0]; decide) (by rw [is0]; decide) own) (found_prod expr)

end Kernel.DescribeProof.KnownReferents
