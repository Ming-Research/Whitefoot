module

public import Whitefoot.ReadProgram.InvariantParsing

/-! The invariant reader observes the children of the productions in
`live`. It uses the text of callees and type arguments only in the value
it returns. The other productions still need derivations so that the whole
declaration can be compared with the parser result. -/

@[expose] public section

namespace Kernel.ReadProgram.Declarations.Transfer
open ReadRecords DeliveryProof Ebnf

def live := ["type_invariant","range_clause","range_binder","relation","truth_call","truth_row",
  "clause_op","compare_op","affine_expr","affine_add_op","affine_term","affine_factor","call","fieldinit_list",
  "fieldinit","atom_list","atom","borrow_expr","place","pbase","psuffix","range_tail"]

def other := ["generics","gparam","capability_bound","fn_sig","param_list","param","result_binding","rtype",
  "type","type_path","targs","targ","const","infix_op","function_arg","pack_use","callee","callee_path",
  "effects","effect","effect_path","epbase","epsuffix","erange","contract_block","contract_define",
  "requires_clause","ensures_clause","result_route","fieldbind","field","doc"]

def group := live ++ other
def active (q : String) := live.contains q || q == "contract_block" || q == "contract_define" ||
    q == "requires_clause" || q == "ensures_clause"

def mark (n : Tree) : Tree := if live.contains n.prod then form n else .node n.prod []
def key (q : String) (n : Tree) : Tree := if live.contains q then form n else .node "" []

structure Nominal where
  e : Setting
  plain : e.inst = none
  noCall : ∀ c, e.called c = none

def feed (m : Nominal) (i : Nat) (a : Around) (n : Tree) := (rewrite m.e i a n).toks.map canon

def Written (n : Tree) (ts : List Tok) : Prop :=
  ∃ u : Tree, ts = u.tokens ∧ Shapes (.ref n.prod) [u] ∧ mark n = mark u

theorem fromSyntax {q : String} {ks : List Tree} {ts : List Tok}
    (away : live.contains q = false) (h : Derives (.ref q) ts) : Written (.node q ks) ts := by
  obtain ⟨ys,sh,eq⟩ := derives_iff_shapes.mp h
  obtain ⟨_,l,rfl,hp,hs⟩ := inv_ref sh
  exact ⟨.node q l,by simpa [Tree.tokensList] using eq.symm,.ref hp hs,by simp only [mark,Tree.prod,away,Bool.false_eq_true,↓reduceIte]⟩

theorem sameRaw {q : String} {ks : List Tree} (sh : Shapes (.ref q) [.node q ks]) :
    Written (.node q ks) ((Tree.node q ks).tokens.map canon) := by
  refine ⟨normal (.node q ks),(normTokens _).symm,normal_shapes sh (by simp [termsE]),?_⟩
  unfold mark
  rw [form_normal,show (normal (.node q ks)).prod = q from rfl]
  rfl

theorem leafOut_eq (m : Nominal) (t : Tok) : leafOut m.e t = {toks := [t]} := by
  simp [leafOut,m.plain]

theorem feedLeaf (m : Nominal) (i : Nat) (a : Around) (t : Tok) : feed m i a (.leaf t) = [canon t] := by
  simp [feed,rewrite,leafOut_eq]

theorem join (xs : List Tree) (f : Tree → Out) :
    (Out.join (xs.map f)).toks.map canon = xs.flatMap (fun k => (f k).toks.map canon) := by
  rw [Out.join]
  dsimp only
  rw [List.map_flatMap,List.flatMap_map]

theorem plainToken {t : Tok} {x : Terminal} (ok : satisfies t x = true) (h : plainTerm x = true) :
    satisfies (canon t) x = true := by
  have s := normal_shapes (Shapes.term ok) (by simpa [termsE] using h)
  obtain ⟨u,e,hu⟩ := inv_term s
  cases e
  exact hu

theorem leafKey (q : String) (t : Tok) : key q (.leaf t) = key q (.leaf (canon t)) := by
  simp [key,form,sym_canon]

theorem canonUpper {t : Tok} (up : t.shape = .upper) : satisfies (canon t) .typeid = true := by
  unfold canon
  split <;> simp [satisfies,up]

theorem lowerConstant {t : Tok} (lo : t.shape = .lower) (head : t.text.toList.head? = some '@') :
    satisfies t .ident = true := by
  have no : t.text ∉ reservedWords := fun h => ReadTrees.fixed_plain _ h head
  simp [satisfies,lo,no]

theorem key_ident {t : Tok} (sat : satisfies t .ident = true) (ne : t.text ≠ ":") :
    sym t = ⟨.lower,"x",0,0⟩ := by simp [sym,sat,ne]

theorem changeIdent (m : Nominal) (a : Around) (read : Bool) {t : Tok} (sat : satisfies t .ident = true)
    (ne : t.text ≠ ":") : ∃ u, (constantOut m.e a read t).toks.map canon = [u] ∧
      satisfies u .ident = true ∧ sym t = sym u := by
  have good : ∀ u : Tok, u.shape = .lower → u.text.toList.head? = some '@' →
      satisfies (canon u) .ident = true ∧ sym t = sym (canon u) := by
    intro u lo head
    have hu := lowerConstant lo head
    have other : u.text ≠ ":" := by intro h;rw [h] at head; contradiction
    exact ⟨plainToken hu rfl,by rw [sym_canon,key_ident hu other,key_ident sat ne]⟩
  unfold constantOut
  split
  · exact ⟨_,rfl,plainToken sat rfl,(sym_canon t).symm⟩
  split
  · rename_i c _
    have head : (constantName c).toList.head? = some '@' := by cases c <;> simp [constantName]
    split <;> exact ⟨_,rfl,good _ rfl head⟩
  · exact ⟨_,rfl,plainToken sat rfl,(sym_canon t).symm⟩

theorem closure : ∀ q ∈ group, onRhs q (fun e => (refsE e).all fun x =>
    group.contains x && (!live.contains q || live.contains x || x == "callee" || x == "targs") &&
      (!active x || active q || x == "contract_block") &&
      (x != "type_path" || q == "type" || q == "gparam")) = true := by
  decide +kernel

theorem opaqueMark {q : String} {ks : List Tree} (h : live.contains q = true ∨ q = "callee" ∨ q = "targs") :
    mark (.node q ks) = form (.node q ks) := by
  rcases h with h | rfl | rfl
  · simp only [mark,Tree.prod,h,↓reduceIte]
  · rfl
  · rfl

theorem finishNode {q : String} {ks ls : List Tree} {e : Ebnf} {ts : List Tok}
    {p : Production} (hp : production? q = some p) (he : p.rhs = e)
    (eq : ts = Tree.tokensList ls) (sh : Shapes e ls) (keys : ks.map (key q) = ls.map (key q)) :
    Written (.node q ks) ts := by
  subst e
  refine ⟨.node q ls,eq,.ref hp sh,?_⟩
  unfold mark
  cases h : live.contains q with
  | false => simp only [Tree.prod,h,Bool.false_eq_true,↓reduceIte]
  | true =>
    have same : ks.map form = ls.map form := by
      have k : key q = form := funext fun n => by simp only [key,h,↓reduceIte]
      rw [k] at keys; exact keys
    simp only [Tree.prod,h,↓reduceIte,form,forms_map,same]

theorem refOf {q : String} {ts : List Tok} {e : Ebnf} (h : rhsIs q e = true) (d : Derives e ts) :
    Derives (.ref q) ts := by
  cases hp : production? q with
  | none => simp [rhsIs,hp] at h
  | some p => exact .ref hp (by rw [rhs_of h hp];exact d)

def BuiltKids (f : Tree → List Tok) (_q : String) (ks : List Tree) :=
  ∀ n ∈ ks, n.prod ≠ "" → n.prod ≠ "type_path" → Written n (f n)

theorem kidsWrite {f : Tree → List Tok} {q : String} {ks : List Tree}
    (kids : BuiltKids f q ks) {n : Tree} (mem : n ∈ ks) {r : String} (prod : n.prod = r)
    (ne : r ≠ "") (other : r ≠ "type_path") : Derives (.ref r) (f n) := by
  obtain ⟨u,eq,h,_⟩ := kids n mem (by rw [prod];exact ne) (by rw [prod];exact other)
  rw [prod] at h
  exact derives_iff_shapes.mpr ⟨[u],h,by simp [Tree.tokensList,eq]⟩

end Kernel.ReadProgram.Declarations.Transfer
