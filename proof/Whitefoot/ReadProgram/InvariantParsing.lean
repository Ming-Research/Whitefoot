module

public import Whitefoot.ReadProgram.InvariantTransport
public import Whitefoot.ReadRecords.LiteralsProof
/-! A tree rebuilt from tokens may have generated names, while grammar
unambiguity applies to shaped tokens. Replace each generated name by an
ordinary name in its own terminal class, and forget token positions. -/

@[expose] public section


namespace Kernel.ReadProgram.Declarations.Transfer
open DeliveryProof ReadRecords

def canon (t : Tok) : Tok :=
  if t.given then
    if t.shape == .upper then ⟨.upper,"X",0,0⟩ else ⟨.lower,"x",0,0⟩
  else ⟨t.shape,t.text,0,0⟩

theorem canon_shape {t : Tok} (v : t.readable = true) : (canon t).shaped = true := by
  unfold canon
  split
  · split <;> decide +kernel
  · rename_i h
    exact (Bool.or_eq_true_iff.mp v).resolve_right h

theorem sym_canon (t : Tok) : sym (canon t) = sym t := by
  unfold canon
  split
  · rename_i h
    rcases ReadTrees.given_shape h with lo | hi
    · have ne : t.text ≠ ":" := by
        intro e
        have head := ReadTrees.given_head h
        rw [e] at head; contradiction
      have word := ReadTrees.given_ident h lo
      have cond : (satisfies t .ident && t.text != ":") = true := by simp [word,ne]
      rw [ite_eq_right (by simp [lo])]
      conv => rhs; rw [sym,ite_eq_left cond]
      rw [sym,ite_eq_left (by decide +kernel)]
    · have word : satisfies t .ident = false := typeid_ident (ReadTrees.given_typeid hi)
      rw [ite_eq_left (by simp [hi])]
      conv => rhs; rw [sym,ite_eq_right (by simp [word]),ite_eq_left (by simp [hi,h])]
      rfl
  · rfl

mutual
def normal : Tree → Tree
  | .leaf t => .leaf (canon t)
  | .node q ks => .node q (normals ks)
def normals : List Tree → List Tree
  | [] => []
  | n :: ns => normal n :: normals ns
end

theorem normal_map (ks : List Tree) : normals ks = ks.map normal := by
  induction ks <;> simp_all [normals]

mutual
theorem normTokens (n : Tree) : (normal n).tokens = n.tokens.map canon := by
  cases n with
  | leaf => rfl
  | node q ks => exact normTokensList ks

theorem normTokensList (ns : List Tree) : Tree.tokensList (normals ns) = (Tree.tokensList ns).map canon := by
  cases ns with
  | nil => rfl
  | cons n ns => rw [normals,Tree.tokensList,Tree.tokensList,List.map_append,normTokens,normTokensList]
end

mutual
theorem form_normal (n : Tree) : form (normal n) = form n := by
  cases n with
  | leaf t => rw [normal,form,form,sym_canon]
  | node q ks => rw [normal,form,form,forms_normal]

theorem forms_normal (ns : List Tree) : forms (normals ns) = forms ns := by
  cases ns with
  | nil => rfl
  | cons n ns => rw [normals,forms,forms,form_normal,forms_normal]
end

def plainTerm : Terminal → Bool
  | .fixed x => x.toList.head? != some '@'
  | _ => true

theorem plainGrammar : ∀ p ∈ grammar, ∀ t ∈ termsE p.rhs, plainTerm t = true := by decide +kernel

theorem normal_shapes {e : Ebnf} {ks : List Tree} (sh : Shapes e ks)
    (plain : ∀ t ∈ termsE e, plainTerm t = true) : Shapes e (ks.map normal) := by
  induction sh with
  | @term x t sat =>
    apply Shapes.term
    change satisfies (canon t) x = true
    unfold canon
    split
    · rename_i h
      rcases ReadTrees.given_terminal h sat with ⟨rfl,lo⟩ | ⟨rfl,hi⟩ | rfl
      · rw [lo]; decide +kernel
      · rw [hi]; rfl
      · have no := plain _ List.mem_cons_self
        simp [plainTerm,ReadTrees.given_head h] at no
    · exact (satisfies_of_shape_text (t := (⟨t.shape,t.text,0,0⟩ : Tok)) (u := t) rfl rfl x).trans sat
  | @ref q p ks hp _ ih =>
    rw [List.map_singleton,normal,normal_map]
    exact .ref hp (ih (plainGrammar p (production_mem hp).1))
  | seqNil => exact .seqNil
  | seqCons _ _ left right =>
    rw [List.map_append]
    simp only [termsE,termsL,List.forall_mem_append] at plain
    exact .seqCons (left plain.1) (right plain.2)
  | alt hx _ ih => exact .alt hx (ih (fun t ht => plain _ (termsL_mem hx ht)))
  | optNone => exact .optNone
  | optSome _ ih => exact .optSome (ih plain)
  | starNil => exact .starNil
  | starCons _ _ left right => rw [List.map_append]; exact .starCons (left plain) (right plain)
  | plus _ _ left right => rw [List.map_append]; exact .plus (left plain) (right plain)

theorem unique {n d : Tree} {q : String} (s : Shapes (.ref q) [n]) (v : Header.Valid n)
    (h : Shapes (.ref q) [d]) (tokens : n.tokens.map canon = d.tokens) : form n = form d := by
  have a : Shapes (.ref q) [normal n] := normal_shapes s (by simp [termsE])
  have norm : ∀ t ∈ (normal n).tokens, t.shaped = true := by
    rw [normTokens]
    intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact canon_shape (v u hu)
  have eq := grammarUnambiguous q _ _ a h norm ((normTokens n).trans tokens)
  rw [← eq,form_normal]

/-- Replace children by derivations of the same nonterminal or tokens of
the same terminal. The new words need only satisfy their own terminals. -/
theorem replace {e : Ebnf} {ks : List Tree} (sh : Shapes e ks) (f : Tree → List Tok) (key : Tree → Tree)
    (terms : ∀ t x, Tree.leaf t ∈ ks → x ∈ termsE e → satisfies t x = true →
      ∃ u, f (.leaf t) = [u] ∧ satisfies u x = true ∧ key (.leaf t) = key (.leaf u))
    (nodes : ∀ q l, Tree.node q l ∈ ks → q ∈ refsE e → Shapes (.ref q) [.node q l] →
      ∃ u, f (.node q l) = u.tokens ∧ Shapes (.ref q) [u] ∧ key (.node q l) = key u) :
    ∃ ys, ks.flatMap f = Tree.tokensList ys ∧ Shapes e ys ∧ ks.map key = ys.map key := by
  induction sh with
  | @term x t sat =>
    obtain ⟨u,eq,h,good⟩ := terms t x List.mem_cons_self List.mem_cons_self sat
    exact ⟨[.leaf u],by simp [eq,Tree.tokensList,Tree.tokens],.term h,by simp [good]⟩
  | @ref q p ks hp h _ =>
    obtain ⟨u,eq,h,good⟩ := nodes q ks List.mem_cons_self List.mem_cons_self (.ref hp h)
    exact ⟨[u],by simp [eq,Tree.tokensList],h,by simp [good]⟩
  | seqNil => exact ⟨[],rfl,.seqNil,rfl⟩
  | optNone => exact ⟨[],rfl,.optNone,rfl⟩
  | starNil => exact ⟨[],rfl,.starNil,rfl⟩
  | optSome _ ih =>
    obtain ⟨ys,eq,h,t⟩ := ih terms nodes
    exact ⟨ys,eq,.optSome h,t⟩
  | alt hx _ ih =>
    obtain ⟨ys,eq,h,t⟩ := ih (fun a b c d => terms a b c (termsL_mem hx d))
      (fun a b c d => nodes a b c (refsL_mem hx d))
    exact ⟨ys,eq,.alt hx h,t⟩
  | seqCons _ _ left right =>
    obtain ⟨xs,ex,hx,tx⟩ := left
      (fun a b c d => terms a b (List.mem_append_left _ c) (by simp [termsE,termsL,d]))
      (fun a b c d => nodes a b (List.mem_append_left _ c) (by simp [refsE,refsL,d]))
    obtain ⟨ys,ey,hy,ty⟩ := right
      (fun a b c d => terms a b (List.mem_append_right _ c) (by rw [termsE] at d; simp [termsE,termsL,d]))
      (fun a b c d => nodes a b (List.mem_append_right _ c) (by rw [refsE] at d; simp [refsE,refsL,d]))
    exact ⟨xs ++ ys,by rw [List.flatMap_append,ex,ey,Tree.tokensList_append],.seqCons hx hy,by rw [List.map_append,List.map_append,tx,ty]⟩
  | starCons _ _ left right | plus _ _ left right =>
    obtain ⟨xs,ex,hx,tx⟩ := left
      (fun a b c => terms a b (List.mem_append_left _ c)) (fun a b c => nodes a b (List.mem_append_left _ c))
    obtain ⟨ys,ey,hy,ty⟩ := right
      (fun a b c => terms a b (List.mem_append_right _ c)) (fun a b c => nodes a b (List.mem_append_right _ c))
    refine ⟨xs ++ ys,by rw [List.flatMap_append,ex,ey,Tree.tokensList_append],?_,by rw [List.map_append,List.map_append,tx,ty]⟩
    first | exact .starCons hx hy | exact .plus hx hy

end Kernel.ReadProgram.Declarations.Transfer
