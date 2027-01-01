module

public import Whitefoot.ReadProgram.CallKeys
public import Whitefoot.ReadProgram.RecordOrigins

/-! # Identifying a written call by a token of its callee -/

@[expose] public section

namespace Kernel.ReadProgram

open ReadRecords DeliveryProof

private def headForms : List String :=
  ["callee", "callee_path", "pack_use", "targs", "targ", "type", "type_path",
    "const", "infix_op", "function_arg", "atom", "atom_list", "borrow_expr",
    "epsuffix", "erange", "fieldinit", "fieldinit_list", "pbase", "place", "psuffix", "range_tail"]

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

/-- A node containing a call strictly below it cannot itself be a
call or a form whose rewriting can discard its children. -/
theorem enclosing_call {p : String} {ks : List Tree} {k n : Tree} {fuel : Nat}
    (good : ReadRecords.Good (.node p ks)) (mem : k ∈ ks)
    (valid : ReadRecords.Good k) (ne : k.prod ≠ "")
    (sub : n ∈ k.all fuel) (kind : n.prod = "call") :
    p ≠ "type" ∧ p ≠ "targs" ∧ p ≠ "type_path" ∧ p ≠ "atom" ∧ p ≠ "epsuffix" ∧
      p ≠ "call" ∧ p ≠ "const" ∧ p ≠ "pbase" ∧ p ≠ "erange" := by
  have impossible : onRhs p (fun e => (refsE e).all headForms.contains) = true → False :=
    fun h => no_call valid (good.among rfl mem ne headForms h) sub kind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro eq <;> subst p <;> apply impossible <;> decide +kernel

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

private theorem child_order {n k : Tree} (order : n.tokens.Pairwise (fun a b => a.start < b.start))
    (mem : k ∈ n.kids) : k.tokens.Pairwise (fun a b => a.start < b.start) := by
  cases n with
  | leaf => cases mem
  | node p kids =>
    change (Tree.tokensList kids).Pairwise _ at order
    rw [Declarations.flat] at order
    exact (List.pairwise_flatMap.mp order).1 k mem

theorem declaration_order {src : SourceProgram} {f : Modules.FileId} {d : Modules.DeclView} {n : Tree}
    (decl : declarationNode (treesOf src .source) f d = some n) :
    ReadRecords.Good n ∧ n.tokens.Pairwise (fun a b => a.start < b.start) := by
  unfold declarationNode at decl
  obtain ⟨tree, hit, picked⟩ := Option.bind_eq_some_iff.mp decl
  obtain ⟨bs, built⟩ := mem_treesOf (ReadRecords.mem_of_lookup hit)
  unfold treeOf at built
  split at built
  · rename_i _ toks run
    cases built
    obtain ⟨items, rfl, every⟩ := L3.SourceRecord.derived_items run
    have test := List.find?_some picked
    have named : n.prod ≠ "" := by simpa using (Bool.and_eq_true_iff.mp test).1
    obtain ⟨item, hi, hn⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some picked)
    exact ⟨(good_item (every item hi)).1.kid hn named,
      child_order (child_order (Declarations.starts run) hi) hn⟩
  · cases built

private theorem call_good {d n : Tree} {fuel : Nat} (good : ReadRecords.Good d)
    (sub : n ∈ d.all fuel) (kind : n.prod = "call") : ReadRecords.Good n := by
  induction fuel generalizing d with
  | zero => cases sub
  | succ fuel ih =>
    cases d with
    | leaf =>
      simp only [Tree.all, List.mem_singleton] at sub
      exact sub.symm ▸ good
    | node p kids =>
      rw [Tree.all] at sub
      rcases List.mem_cons.mp sub with rfl | rest
      · exact good
      obtain ⟨k, mem, inside⟩ := List.mem_flatMap.mp rest
      rcases good.below mem with ⟨t, rfl⟩ | valid
      · cases fuel <;> simp [Tree.all] at inside
        subst n
        exact absurd kind (by change "" ≠ "call"; decide)
      exact ih valid inside

/-- For each linked entry, decoding its token in the caller's original
declaration recovers a unique call. Its site includes any marker and
extends through the last argument and closing parenthesis. -/
theorem outer_written {g : Given} {src : SourceProgram} {i : Modules.Inst} {c : OuterCall}
    (mem : c ∈ (outerOf (builtOf g src)).calls)
    (caller : c.caller = (builtOf g src).parts.name i) :
    let b := builtOf g src
    ∃ m f d decl n a, Modules.definitionOf b.parts.raw i.fn = some (m,f,d) ∧
      declarationNode b.parts.trees f d = some decl ∧ n ∈ decl.subtrees ∧
      ReadRecords.Good n ∧ CalleeAt n a ∧ c.site = nodeSpan f n ∧
      (b.spread.back c.offset c.offset).2.1 = a.start ∧
      ∀ other z, other ∈ decl.subtrees → CalleeAt other z →
        (b.spread.back c.offset c.offset).2.1 = z.start → other = n := by
  intro b
  obtain ⟨u, tree, unit, origin⟩ := outer_origin mem
  obtain ⟨j, m, f, d, pt, w, n, callee, a, t, expanded, inst, defn, _, site, name,
    picked, child, head, _, _, _, offset, back, _⟩ := origin
  have named := (Declarations.unit_key unit inst).1
  have same := name_injective (named.symm.trans (name.symm.trans caller))
  subst j
  cases decl : declarationNode (builtOf g src).parts.trees f d with
  | none =>
    rw [decl] at picked
    contradiction
  | some root =>
    rw [decl] at picked
    have sub : n ∈ root.subtrees := List.mem_of_find?_eq_some picked
    have test := List.find?_some picked
    obtain ⟨prod, span⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨good, order⟩ := declaration_order (src := src) decl
    have kind : n.prod = "call" := eq_of_beq prod
    have valid := call_good good sub kind
    have found := valid.child child
    have atHead : CalleeAt n a :=
      ⟨kind, callee, found.mem, found.good, found.prod, List.mem_of_head? head⟩
    have decoded : (b.spread.back c.offset c.offset).2.1 = a.start := by rw [offset]; exact back
    refine ⟨m, f, d, root, n, a, defn, decl, sub, valid, atHead,
      site.trans (eq_of_beq span).symm, decoded, ?_⟩
    intro other z otherSub otherHead start
    exact call_identity order otherSub sub otherHead atHead (start.symm.trans decoded)

end Kernel.ReadProgram
