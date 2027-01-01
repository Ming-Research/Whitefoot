module

public import Whitefoot.ReadProgram.CallTokens
public import Whitefoot.ReadProgram.RecordOrigins

/-! # Identifying a written call by a token of its callee -/

@[expose] public section

namespace Kernel.ReadProgram

open ReadRecords DeliveryProof

private def headForms : List String :=
  ["callee", "callee_path", "pack_use", "targs", "targ", "type", "type_path",
    "const", "infix_op", "function_arg"]

set_option maxRecDepth 4096 in
private theorem closed_heads :
    headForms.all (fun q => onRhs q (fun e => (refsE e).all headForms.contains)) = true := by
  decide +kernel

/-- A function argument in a type argument list can contain another
callee, but never a call. -/
private theorem no_call {d n : Tree} {fuel : Nat} (good : ReadRecords.Good d)
    (form : d.prod ∈ headForms) (sub : n ∈ d.all fuel) : n.prod ≠ "call" := by
  induction fuel generalizing d with
  | zero => cases sub
  | succ fuel ih =>
    cases d with
    | leaf => exact absurd form (by change "" ∉ headForms; decide)
    | node p kids =>
      rw [Tree.all] at sub
      rcases List.mem_cons.mp sub with rfl | rest
      · intro call
        rw [call] at form
        exact absurd form (by decide)
      obtain ⟨k, hk, inside⟩ := List.mem_flatMap.mp rest
      rcases good.below hk with ⟨t, rfl⟩ | valid
      · cases fuel <;> simp [Tree.all] at inside
        subst n
        change "" ≠ "call"
        decide
      have ne : k.prod ≠ "" := by
        obtain ⟨r, prod, _⟩ := valid.derived
        intro eq
        have missing : production? "" = none := by decide +kernel
        rw [eq, missing] at prod
        contradiction
      exact ih valid (good.among rfl hk ne headForms (List.all_eq_true.mp closed_heads _ form)) inside

def CalleeAt (n : Tree) (a : Tok) : Prop :=
  n.prod = "call" ∧ ∃ k ∈ n.kids, ReadRecords.Good k ∧ k.prod = "callee" ∧ a ∈ k.tokens

theorem CalleeAt.token {n : Tree} {a : Tok} (h : CalleeAt n a) : a ∈ n.tokens := by
  obtain ⟨_, k, mem, _, _, tok⟩ := h
  cases n with
  | leaf => cases mem
  | node => exact mem_tokensList.mpr ⟨k, mem, tok⟩

private theorem outside {p : String} {kids : List Tree} {n : Tree} {a b : Tok} {fuel : Nat}
    (order : (kids.flatMap Tree.tokens).Pairwise (fun t u => t.start < u.start))
    (root : CalleeAt (.node p kids) a) (other : CalleeAt n b) (same : a.start = b.start)
    (sub : n ∈ kids.flatMap (Tree.all fuel)) : False := by
  obtain ⟨_, k, mem, good, form, tok⟩ := root
  obtain ⟨j, hj, inside⟩ := List.mem_flatMap.mp sub
  have eq := Declarations.same_child kids order k j mem hj a b tok
    (subtree_token inside other.token) same
  subst j
  exact no_call good (by rw [form]; decide) inside other.1

/-- Markers can precede the callee. Its own first token suffices to
identify the entire call, including both ends of its byte span. -/
theorem call_identity {d n m : Tree} {a b : Tok} {fuel : Nat}
    (order : d.tokens.Pairwise (fun t u => t.start < u.start))
    (left : n ∈ d.all fuel) (right : m ∈ d.all fuel)
    (first : CalleeAt n a) (second : CalleeAt m b) (same : a.start = b.start) : n = m := by
  induction fuel generalizing d with
  | zero => cases left
  | succ fuel ih =>
    cases d with
    | leaf => simp only [Tree.all, List.mem_singleton] at left right; exact left.trans right.symm
    | node p kids =>
      change (Tree.tokensList kids).Pairwise _ at order
      rw [Declarations.flat] at order
      rw [Tree.all] at left right
      rcases List.mem_cons.mp left with rfl | l <;> rcases List.mem_cons.mp right with rfl | r
      · rfl
      · exact False.elim (outside order first second same r)
      · exact False.elim (outside order second first same.symm l)
      obtain ⟨x, hx, lx⟩ := List.mem_flatMap.mp l
      obtain ⟨y, hy, ry⟩ := List.mem_flatMap.mp r
      have eq := Declarations.same_child kids order x y hx hy a b (subtree_token lx first.token)
        (subtree_token ry second.token) same
      subst y
      exact ih ((List.pairwise_flatMap.mp order).1 x hx) lx ry

end Kernel.ReadProgram
