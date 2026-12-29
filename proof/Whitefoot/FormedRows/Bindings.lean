import Whitefoot.FormedRows.Statements

/-! # Where each binding statement keeps its right side -/

namespace Kernel.FormedRows

open DeliveryProof ReadRecords Ebnf

def PlainBinder (x : Tree) := x.prod ∉ "place" :: "call" :: letRights

private theorem plain_list {e : Ebnf} {ks : List Tree} (shape : Shapes e ks)
    (none : ∀ q ∈ refsE e, q ∉ "place" :: "call" :: letRights) :
    ∀ x ∈ ks, PlainBinder x := by
  intro x mem
  cases x with
  | leaf => change "" ∉ "place" :: "call" :: letRights; decide
  | node => exact none _ (kid_ref shape mem)

inductive Binding : Tree → Prop
  | simple (l x eq : Tok) {p : String} (ks : List Tree) :
      x.text ≠ "(" → x.shape = .lower → p ∈ letRights →
      Binding (.node "let_stmt" [.leaf l, .leaf x, .leaf eq, .node p ks])
  | tuple (l x : Tok) (pre ck : List Tree) (semi : Tok) :
      x.text = "(" → (∀ k ∈ pre, PlainBinder k) →
      Binding (.node "let_stmt" (.leaf l :: .leaf x :: (pre ++ [.node "call" ck, .leaf semi])))
  | destruct (l : Tok) (ty : Tree) (pre ps : List Tree) (semi : Tok) :
      (PlainBinder ty) →
      (∀ rest, formOf (.node "let_stmt" (.leaf l :: ty :: rest)) = some ("let_stmt", "destructure")) →
      (∀ k ∈ pre, PlainBinder k) →
      Binding (.node "let_stmt" (.leaf l :: ty :: (pre ++ [.node "place" ps, .leaf semi])))

private theorem plain_leaf (t : Tok) : PlainBinder (.leaf t) := by
  change "" ∉ "place" :: "call" :: letRights
  decide

theorem binding {ks : List Tree} (h : Good (.node "let_stmt" ks)) : Binding (.node "let_stmt" ks) := by
  have shape := h.rhs (q := "let_stmt") rfl (e := .seq [k "let", .alt [
    .seq [.term .ident, k "=", .alt [r "ordinary_let_rhs", r "propagate_let_rhs", r "value_match", r "value_if"]],
    .seq [k "(", .term .ident, .plus (.seq [k ",", .term .ident]), k ")", k "=", r "call", k ";"],
    .seq [.alt [.term .typeid, r "type_path"], k "(",
      .opt (.alt [.seq [r "fieldbind_list", .opt (.seq [k ",", k ".."])], k ".."]), k ")", k "=", .opt (k "move"),
      r "place", k ";"]]]) (by decide +kernel)
  simp only [Tree.kids] at shape
  obtain ⟨l, _, rfl, _, after⟩ := seq_term shape
  obtain ⟨_, _, rfl, alt, end_⟩ := inv_seqCons after
  cases inv_seqNil end_
  simp only [List.append_nil] at h ⊢
  obtain ⟨_, which, rhs⟩ := inv_alt alt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at which
  rcases which with rfl | rfl | rfl
  · obtain ⟨x, _, rfl, sat, right⟩ := seq_term rhs
    have ne := Word.ne (t := x) (x := .ident) ⟨h.leaf (by simp [Tree.kids]), sat⟩ (s := "(") (by decide +kernel)
    have lower : x.shape = .lower := eq_of_beq (Bool.and_eq_true_iff.mp sat).1
    obtain ⟨eq, _, rfl, _, more⟩ := seq_term right
    obtain ⟨_, _, rfl, opt, done⟩ := inv_seqCons more
    cases inv_seqNil done
    obtain ⟨_, kind, tree⟩ := inv_alt opt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
    rcases kind with rfl | rfl | rfl | rfl <;>
      obtain ⟨_, _, rfl, _, _⟩ := inv_ref tree <;>
      exact .simple l x eq _ ne lower (by decide)
  · obtain ⟨x, _, rfl, sat, right⟩ := seq_term rhs
    obtain ⟨pre, _, rfl, front, tail⟩ := inv_seqApp
      (xs := [.term .ident, .plus (.seq [k ",", .term .ident]), k ")", k "="])
      (ys := [r "call", k ";"]) right
    obtain ⟨ck, _, rfl, last⟩ := seq_ref tail
    obtain ⟨semi, _, rfl, _, done⟩ := seq_term last
    cases inv_seqNil done
    exact .tuple l x pre ck semi (eq_of_beq sat) (plain_list front (by simp [refsE, refsL]))
  · obtain ⟨_, _, rfl, ty, more⟩ := inv_seqCons rhs
    obtain ⟨pre, _, rfl, front, tail⟩ := inv_seqApp
      (xs := [k "(", .opt (.alt [.seq [r "fieldbind_list", .opt (.seq [k ",", k ".."])], k ".."]),
        k ")", k "=", .opt (k "move")]) (ys := [r "place", k ";"]) more
    have kept := plain_list front (by simp [refsE, refsL, letRights])
    obtain ⟨ps, _, rfl, last⟩ := seq_ref tail
    obtain ⟨semi, _, rfl, _, done⟩ := seq_term last
    cases inv_seqNil done
    obtain ⟨_, kind, tree⟩ := inv_alt ty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
    rcases kind with rfl | rfl
    · obtain ⟨t, rfl, sat⟩ := inv_term tree
      have ne := Word.ne (t := t) (x := .typeid) ⟨h.leaf (by simp [Tree.kids]), sat⟩ (s := "(") (by decide +kernel)
      have upper : t.shape = .upper := eq_of_beq sat
      exact .destruct l (.leaf t) pre ps semi (plain_leaf t)
        (fun rest => by simp [formOf, ne, upper]) kept
    · obtain ⟨_, path, rfl, _, _⟩ := inv_ref tree
      exact .destruct l (.node "type_path" path) pre ps semi
        (by change "type_path" ∉ "place" :: "call" :: letRights; decide) (fun _ => rfl) kept

end Kernel.FormedRows
