module

public import Whitefoot.ReadProgram.BindingNames

/-! A second occurrence of a struct can have different offsets and names.
A clause read uses the shape of the relation and the values of its literals.
The lengths of callee paths can also differ, so the bound on the second
read must come from the second tree. -/

@[expose] public section

namespace Kernel.ReadProgram.Declarations.Transfer
open DeliveryProof ReadRecords

def sym (t : Tok) : Tok :=
  if satisfies t .ident && t.text != ":" then ⟨.lower,"x",0,0⟩
  else if t.given && t.shape == .upper then ⟨.upper,"X",0,0⟩
  else ⟨t.shape,t.text,0,0⟩

mutual
def form : Tree → Tree
  | .leaf t => .leaf (sym t)
  | .node q ks => .node q (if q == "callee" || q == "targs" then [] else forms ks)
def forms : List Tree → List Tree
  | [] => []
  | k :: ks => form k :: forms ks
end

theorem forms_map (ks : List Tree) : forms ks = ks.map form := by
  induction ks <;> simp_all [forms]

theorem prod (n : Tree) : (form n).prod = n.prod := by cases n <;> rfl

def weight (n : Tree) := n.tokens.length
def size (ks : List Tree) := (Tree.tokensList ks).length

@[simp] theorem size_nil : size [] = 0 := rfl
@[simp] theorem size_cons (k : Tree) (ks : List Tree) : size (k::ks) = weight k + size ks := by
  simp [weight,size,Tree.tokensList]

theorem kids_size (n : Tree) : size n.kids ≤ weight n := by
  cases n with
  | leaf => exact Nat.zero_le _
  | node => exact Nat.le_refl _

theorem smaller {n : Tree} {ks : List Tree} (h : n ∈ ks) : weight n ≤ size ks := by
  induction ks with
  | nil => cases h
  | cons k ks ih =>
    rw [size_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · specialize ih h; omega

theorem subsize {xs ys : List Tree} (h : xs.Sublist ys) : size xs ≤ size ys := by
  induction h <;> simp_all <;> omega

structure Sound (n : Tree) : Prop where
  positive : 0 < weight n
  shape : ∀ q ks, n = .node q ks → Shapes (.ref q) [n]

theorem Sound.ofNode {q : String} {ks : List Tree} (h : Shapes (.ref q) [.node q ks]) (no : q ∉ nullNames) :
    Sound (.node q ks) := by
  refine ⟨?_,fun _ _ e => by cases e; exact h⟩
  apply List.length_pos_iff.mpr
  intro empty
  have bad := null_of h (by rw [Tree.tokensList,empty]; rfl)
  exact no (List.contains_iff_mem.mp bad)

theorem Sound.kids {n : Tree} (h : Sound n) : ∀ k ∈ n.kids, Sound k := by
  cases n with
  | leaf => simp [Tree.kids]
  | node q ks =>
    obtain ⟨p,hp,hs⟩ := ReadTrees.shapes_kids (h.shape q ks rfl)
    intro k hk
    rcases kid_of hs k hk with ⟨t,_,rfl,_⟩ | ⟨r,l,rfl,mem,sh⟩
    · exact ⟨Nat.zero_lt_succ _,fun _ _ e => nomatch e⟩
    exact Sound.ofNode sh (grammar_refs_nonnull _ (production_mem hp).1 _ mem)

structure Same (a b : Tree) : Prop where
  eq : form a = form b
  good : Sound b

structure Alike (xs ys : List Tree) : Prop where
  eq : forms xs = forms ys
  good : ∀ k ∈ ys, Sound k

theorem Same.prodEq {a b : Tree} (h : Same a b) : a.prod = b.prod := by
  rw [← prod a,h.eq,prod]

theorem Same.kids {a b : Tree} (h : Same a b) (no : a.prod ≠ "callee" ∧ a.prod ≠ "targs") :
    Alike a.kids b.kids := by
  refine ⟨?_,h.good.kids⟩
  have e := h.eq
  cases a <;> cases b <;> simp only [form, Tree.node.injEq, reduceCtorEq] at e
  · rfl
  · obtain ⟨rfl,e⟩ := e
    simp only [Tree.prod] at no
    simpa [no,Tree.kids] using e

theorem Alike.cons {x : Tree} {xs ys : List Tree} (h : Alike (x::xs) ys) :
    ∃ y tail, ys = y::tail ∧ Same x y ∧ Alike xs tail := by
  obtain ⟨e,s⟩ := h
  cases ys with
  | nil => cases e
  | cons y tail =>
    obtain ⟨a,b⟩ := List.cons.inj e
    exact ⟨y,tail,rfl,⟨a,s _ List.mem_cons_self⟩,b,fun k hk => s k (List.mem_cons_of_mem _ hk)⟩

theorem Alike.nil {ys : List Tree} (h : Alike [] ys) : ys = [] := by
  cases ys with
  | nil => rfl
  | cons => cases h.eq

theorem Same.leaf {t : Tok} {y : Tree} (h : Same (.leaf t) y) :
    ∃ u, y = .leaf u ∧ sym t = sym u := by
  cases y with
  | leaf u => exact ⟨u,rfl,Tree.leaf.inj h.eq⟩
  | node => cases h.eq

theorem Same.node {q : String} {ks : List Tree} {y : Tree} (h : Same (.node q ks) y) :
    ∃ l, y = .node q l := by
  cases y with
  | leaf => cases h.eq
  | node p l => exact ⟨l,by rw [show q = p from h.prodEq]⟩

theorem Alike.filter {xs ys : List Tree} (h : Alike xs ys) (q : String) :
    Alike (xs.filter (·.prod == q)) (ys.filter (·.prod == q)) := by
  induction xs generalizing ys with
  | nil => obtain rfl := h.nil; exact h
  | cons x xs ih =>
    obtain ⟨y,l,rfl,a,b⟩ := h.cons
    specialize ih b
    rw [List.filter_cons,List.filter_cons,a.prodEq]
    split
    · exact ⟨by rw [forms,forms,a.eq,ih.eq],List.forall_mem_cons.mpr ⟨a.good,ih.good⟩⟩
    · exact ih

theorem sameWord {s : String} (kw : reservedWords.contains s = true ∨ s = ":")
    (lower : s ≠ "x") (t : Tok) : (sym t).text = s ↔ t.text = s := by
  unfold sym
  split
  · rename_i ok
    have no : t.text ≠ s := by
      intro e
      rcases kw with kw | rfl
      · have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
        rw [e,kw] at h; cases h
      · simp [e] at ok
    exact iff_of_false (Ne.symm lower) no
  · split
    · rename_i given
      have head := ReadTrees.given_head (Bool.and_eq_true_iff.mp given).1
      have ne : s.toList.head? ≠ some '@' := by
        rcases kw with h | rfl
        · exact ReadTrees.fixed_plain _ (List.contains_iff_mem.mp h)
        · decide
      have cap : s ≠ "X" := by
        rintro rfl
        exact absurd kw (by decide +kernel)
      exact iff_of_false (Ne.symm cap) (fun e => ne (e ▸ head))
    · rfl

theorem literal (t : Tok) : Kernel.literalValue (sym t) = Kernel.literalValue t := by
  unfold sym
  split
  · rename_i h
    have ident := (Bool.and_eq_true_iff.mp h).1
    have lo : t.shape = .lower := eq_of_beq (Bool.and_eq_true_iff.mp ident).1
    have no : t.text ≠ "unit" := by
      intro e
      have bad := (Bool.and_eq_true_iff.mp ident).2
      rw [e,show reservedWords.contains "unit" = true by decide +kernel] at bad
      cases bad
    simp [Kernel.literalValue,literalShape?,lo,no]
  · split
    · rename_i given
      have hi : t.shape = .upper := eq_of_beq (Bool.and_eq_true_iff.mp given).2
      simp [Kernel.literalValue,literalShape?,hi]
    · rfl

theorem Alike.one {x : Tree} {ys : List Tree} (h : Alike [x] ys) :
    ∃ y, ys = [y] ∧ Same x y := by
  obtain ⟨y,l,rfl,hx,hl⟩ := h.cons
  exact ⟨y,by rw [hl.nil],hx⟩

theorem Alike.has {xs ys : List Tree} (h : Alike xs ys) {s : String}
    (kw : reservedWords.contains s = true) (lo : s ≠ "x") : hasLeaf xs s = hasLeaf ys s := by
  induction xs generalizing ys with
  | nil => rw [h.nil]
  | cons x xs ih =>
    obtain ⟨y,l,rfl,a,b⟩ := h.cons
    simp only [hasLeaf,List.any_cons] at ih ⊢
    rw [ih b]
    cases x with
    | node =>
      obtain ⟨_,rfl⟩ := a.node
      rfl
    | leaf t =>
      obtain ⟨u,rfl,eq⟩ := a.leaf
      have same : t.text = s ↔ u.text = s := (sameWord (.inl kw) lo t).symm.trans (by rw [eq]; exact sameWord (.inl kw) lo u)
      have word : (t.text == s) = (u.text == s) := Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using same)
      simp only [word]

theorem Alike.find {xs ys : List Tree} (h : Alike xs ys) (q : String) :
    ((xs.find? (·.prod == q) = none ∧ ys.find? (·.prod == q) = none) ∨
      ∃ x y, xs.find? (·.prod == q) = some x ∧ ys.find? (·.prod == q) = some y ∧
        Same x y ∧ x.prod = q ∧ weight y ≤ size ys) := by
  induction xs generalizing ys with
  | nil => rw [h.nil]; exact .inl ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨y,l,rfl,a,b⟩ := h.cons
    rw [List.find?_cons,List.find?_cons,a.prodEq]
    split
    · rename_i found
      exact .inr ⟨x,y,rfl,rfl,a,a.prodEq.trans (eq_of_beq found),smaller List.mem_cons_self⟩
    · rcases ih b with no | ⟨t,u,ht,hu,s,p,w⟩
      · exact .inl no
      · exact .inr ⟨t,u,ht,hu,s,p,by rw [size_cons]; omega⟩

end Kernel.ReadProgram.Declarations.Transfer
