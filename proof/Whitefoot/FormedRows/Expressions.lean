module

public import Whitefoot.FormedRows.Evaluation

/-! # The operands each expression evaluates -/

@[expose] public section


namespace Kernel.FormedRows

open DeliveryProof ReadRecords Ebnf

structure Operand (fuel : Nat) (a : Tree) : Prop where
  shape : AtomShape a
  enough : 2 * a.tokens.length + 4 ≤ fuel

def Atoms (fuel : Nat) (xs : List Tree) : Prop := ∀ a ∈ xs, Operand fuel a

def Initializer (fuel : Nat) (f : Tree) : Prop :=
  ∃ n c a, f = .node "fieldinit" [.leaf n, c, a] ∧ Operand fuel a

structure CallShape (fuel : Nat) (ck : List Tree) : Prop where
  callee : ∃ c, ck.find? (·.prod == "callee") = some c
  positional : ∀ ks, Tree.node "atom_list" ks ∈ ck → Atoms fuel (ks.filter (·.prod == "atom"))
  named : ∀ ks, Tree.node "fieldinit_list" ks ∈ ck →
    ∀ i ∈ ks.filter (·.prod == "fieldinit"), Initializer fuel i

inductive Expression (fuel : Nat) : Tree → Prop
  | atom {ks} : Operand fuel (.node "atom" ks) → Expression fuel (.node "expr" [.node "atom" ks])
  | infixOp {a b} (op : Tree) : Operand fuel a → Operand fuel b →
      Expression fuel (.node "expr" [a, .node "infix_tail" [op, b]])
  | truth (row : Tree) {rest} : Atoms fuel (rest.filter (·.prod == "atom")) →
      Expression fuel (.node "expr" [.node "truth_apply" (row :: rest)])
  | call {ck} : CallShape fuel ck → Expression fuel (.node "expr" [.node "call" ck])

variable {fuel : Nat}

theorem CallShape.args {ck} (h : CallShape fuel ck) : Atoms fuel ((callArgs ck).map (·.2)) := by
  intro a mem
  obtain ⟨arg, argMem, rfl⟩ := List.mem_map.mp mem
  unfold callArgs at argMem
  split at argMem
  · next ks found =>
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp argMem
      exact h.positional ks (List.mem_of_find?_eq_some found) b hb
  · next q ks ne found =>
      have which := List.find?_some found
      simp only [Tree.prod, Bool.or_eq_true, beq_iff_eq] at which
      rcases which with rfl | rfl
      · exact (ne rfl).elim
      obtain ⟨i, hi, eq⟩ := List.mem_filterMap.mp argMem
      obtain ⟨n, c, a, rfl, ok⟩ := h.named ks (List.mem_of_find?_eq_some found) i hi
      simp only [Tree.kids, Option.some.injEq] at eq
      subst arg
      exact ok
  · cases argMem

/-- Keep the enclosing statement's fuel while descending to an operand. -/
structure Within (fuel : Nat) (n : Tree) : Prop extends Checked n where
  enough : 2 * n.tokens.length + 4 ≤ fuel

theorem Within.child {q r : String} {ks js : List Tree} (h : Within fuel (.node q ks))
    (mem : Tree.node r js ∈ ks) (live : active q = true := by decide)
    (name : r ∉ ["", "stmt", "if_stmt", "value_if"] := by decide) : Within fuel (.node r js) := by
  have bound := token_bound (n := .node q ks) (k := .node r js) mem
  have := h.enough
  exact ⟨h.toChecked.child mem live name, by omega⟩

theorem Within.operand {ks} (h : Within fuel (.node "atom" ks)) : Operand fuel (.node "atom" ks) :=
  ⟨h.toChecked.atom, h.enough⟩

private theorem filter_atoms {q : String} {ks} (h : Within fuel (.node q ks)) (live : active q = true) :
    Atoms fuel (ks.filter (·.prod == "atom")) := by
  intro a ha
  obtain ⟨mem, name⟩ := List.mem_filter.mp ha
  cases a with
  | leaf => cases name
  | node p js =>
    have eq : p = "atom" := eq_of_beq name
    subst p
    exact (h.child mem live).operand

theorem Within.call {ck} (h : Within fuel (.node "call" ck)) : CallShape fuel ck := by
  refine ⟨h.good.has (q := "call") rfl "callee" (by decide +kernel),
    fun ks mem => filter_atoms (h.child mem) rfl, ?_⟩
  intro ks mem i hi
  obtain ⟨inside, name⟩ := List.mem_filter.mp hi
  cases i with
  | leaf => cases name
  | node p js =>
    have eq : p = "fieldinit" := eq_of_beq name
    subst p
    have init := (h.child mem).child inside
    have body : Shapes (.seq [.term .ident, k ":", r "atom"]) js :=
      init.good.rhs (q := "fieldinit") rfl (by decide +kernel)
    obtain ⟨n, _, rfl, _, s⟩ := seq_term body
    obtain ⟨c, _, rfl, _, s'⟩ := seq_term s
    obtain ⟨a, _, rfl, done⟩ := seq_ref s'
    obtain rfl := inv_seqNil done
    exact ⟨n, .leaf c, .node "atom" a, rfl, (init.child (r := "atom") (js := a) (by simp)).operand⟩

theorem Within.expression {ks} (h : Within fuel (.node "expr" ks)) : Expression fuel (.node "expr" ks) := by
  have body : Shapes (.alt [.seq [r "atom", .opt (r "infix_tail")], r "call", r "truth_apply"]) ks :=
    h.good.rhs (q := "expr") rfl (by decide +kernel)
  obtain ⟨e, mem, shape⟩ := inv_alt body
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · obtain ⟨a, _, rfl, tail⟩ := seq_ref shape
    have left := (h.child (r := "atom") (js := a) List.mem_cons_self).operand
    rcases seq_opt tail with done | ⟨_, _, rfl, right, done⟩
    · obtain rfl := inv_seqNil done
      exact .atom left
    obtain rfl := inv_seqNil done
    obtain ⟨_, is, rfl, _, _⟩ := inv_ref right
    have ih := h.child (r := "infix_tail") (js := is) (by simp)
    have parts : Shapes (.seq [.alt [r "infix_op", r "compare_op"], r "atom"]) is :=
      ih.good.rhs (q := "infix_tail") rfl (by decide +kernel)
    obtain ⟨_, _, rfl, op, arg⟩ := inv_seqCons parts
    obtain ⟨b, _, rfl, done⟩ := seq_ref arg
    obtain rfl := inv_seqNil done
    obtain ⟨e, which, opShape⟩ := inv_alt op
    simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl <;>
      obtain ⟨_, _, rfl, _, _⟩ := inv_ref opShape <;>
      exact .infixOp _ left (ih.child (r := "atom") (js := b) (by simp)).operand
  · obtain ⟨_, ck, rfl, _, _⟩ := inv_ref shape
    exact .call (h.child List.mem_cons_self).call
  · obtain ⟨_, ts, rfl, _, _⟩ := inv_ref shape
    have tt := h.child (r := "truth_apply") (js := ts) List.mem_cons_self
    obtain ⟨row, found⟩ := tt.good.has (q := "truth_apply") rfl "truth_row" (by decide +kernel)
    cases ts with
    | nil => cases found
    | cons t rest =>
      apply Expression.truth
      intro a ha
      exact filter_atoms tt rfl a (List.mem_filter.mpr
        ⟨List.mem_cons_of_mem _ (List.mem_filter.mp ha).1, (List.mem_filter.mp ha).2⟩)

variable {P : Type} {K : Control P → Prop} {prm : RowParams} {src : Source} {act : ActId}
  {scope : List (String × String)}

theorem Operand.ends {a} (h : Operand fuel a) {k : Held → Row P} (hk : ∀ v, RowEnds K Other (k v)) :
    RowEnds K Other (withAtom prm src act scope fuel a k) :=
  (evaluation K prm src act scope fuel).atom h.shape h.enough hk

theorem Atoms.ends {xs} (h : Atoms fuel xs) {k : List Held → Row P} (hk : ∀ vs, RowEnds K Other (k vs)) :
    RowEnds K Other (withAtoms prm src act scope fuel xs k) := by
  induction xs generalizing k with
  | nil => exact hk []
  | cons a rest ih =>
    rw [withAtoms]
    exact (h a List.mem_cons_self).ends fun v =>
      ih (fun b mem => h b (List.mem_cons_of_mem _ mem)) fun vs => hk (v :: vs)

private theorem operation_ends (formed : SourceFormed prm src) {row ts vs} {k : Held → Row P}
    (hk : ∀ v, RowEnds K Other (k v)) : RowEnds K Other (fromResult (prm.operation row ts vs) k) := by
  unfold fromResult
  split
  · exact hk _
  · exact .outside _ (formed.operation _ _ _ _ (by assumption))

theorem Expression.ends (formed : SourceFormed prm src) {e} (h : Expression fuel e)
    {k : Held → Row P} (hk : ∀ v, RowEnds K Other (k v)) :
    RowEnds K Other (withExpr prm src act scope fuel e k) := by
  cases h with
  | atom a => exact a.ends hk
  | @infixOp a b op left right =>
    have args : Atoms fuel [a, b] := fun a mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact left
      · cases List.mem_singleton.mp mem
        exact right
    simp only [withExpr, Tree.kids]
    apply args.ends
    intro hs
    split
    · exact operation_ends formed hk
    · exact .outside _ (by decide +kernel)
  | truth row args =>
    simp only [withExpr, Tree.kids]
    apply args.ends
    intro hs
    split
    · exact operation_ends formed hk
    · exact .outside _ (by decide +kernel)
  | @call ck call =>
    obtain ⟨callee, found⟩ := call.callee
    simp only [withExpr, Tree.kids, resolveCall, found]
    repeat' first
      | exact .outside _ (by decide +kernel)
      | exact hk _
      | exact operation_ends formed hk
      | exact .read _ _ fun _ => .read _ _ fun _ => .write _ _ _ (.write _ _ _ (hk _))
      | (apply call.args.ends; intro)
      | exact .outside _ (formed.callee _ _ (by assumption))
      | exact .outside _ (no_instance _)
      | split

end Kernel.FormedRows
